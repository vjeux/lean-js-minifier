// page.jsx written by hand in Rust, to see what there is to gain without Node. Its bytes are compared with those that the compiled page gives. Nothing of it is proved.
use std::{hint::black_box, time::Instant};
struct Link { href: String, label: String }
struct Column { title: String, links: Vec<Link> }
struct Product { id: u32, slug: String, image: String, name: String, stock: u32, rating: u32, reviews: u32, cents: u32, was: u32, tags: Vec<String>, text: String }
struct Data { theme: String, reviews: String, buy: String, sale: String, sold_out: String, here: String, title: String, page: u32, pages: u32, nav: Vec<Link>, columns: Vec<Column>, products: Vec<Product> }
struct Out { bytes: Vec<u8>, last_is_text: bool }
impl Out {
    fn raw(&mut self, t: &str) { self.bytes.extend_from_slice(t.as_bytes()) }
    fn put(&mut self, t: &str) { self.raw(t); self.last_is_text = false }
    fn escaped(&mut self, t: &str) {
        let (b, mut from) = (t.as_bytes(), 0);
        for (i, &c) in b.iter().enumerate() {
            let e: &[u8] = match c { b'"' => b"&quot;", b'&' => b"&amp;", b'\'' => b"&#x27;", b'<' => b"&lt;", b'>' => b"&gt;", _ => continue };
            self.bytes.extend_from_slice(&b[from..i]); self.bytes.extend_from_slice(e); from = i + 1;
        }
        self.bytes.extend_from_slice(&b[from..]);
    }
    fn begins_text(&mut self) { if self.last_is_text { self.raw("<!-- -->") } self.last_is_text = true }
    fn text(&mut self, t: &str) { if !t.is_empty() { self.begins_text(); self.escaped(t) } }
    fn digits(&mut self, mut n: u32) { let mut d = [0u8; 10]; let mut i = 10; loop { i -= 1; d[i] = b'0' + (n % 10) as u8; n /= 10; if n == 0 { break } } self.bytes.extend_from_slice(&d[i..]) }
    fn number(&mut self, n: u32) { self.begins_text(); self.digits(n) }
    fn cents(&mut self, n: u32) { self.digits(n / 100); self.bytes.extend_from_slice(&[b'.', b'0' + (n / 10 % 10) as u8, b'0' + (n % 10) as u8]) }
    fn link(&mut self, l: &Link, theme: &str, active: bool) {
        self.raw("<li><a href=\""); self.escaped(&l.href); self.raw("\" class=\"link "); self.escaped(theme);
        self.put(if active { " active\" aria-current=\"page\">" } else { "\">" }); self.text(&l.label); self.put("</a></li>");
    }
}
fn page(d: &Data, size: usize) -> Vec<u8> {
    let mut o = Out { bytes: Vec::with_capacity(size), last_is_text: false };
    o.put("<div class=\"layout\"><header><h1>Shop</h1><nav aria-label=\"Main\"><ul>");
    for l in &d.nav { o.link(l, &d.theme, l.href == d.here) }
    o.put("</ul></nav></header><main><h2>"); o.text(&d.title); o.put("</h2><p>");
    o.number(d.products.iter().filter(|p| p.cents > 0).count() as u32); o.text(" products, page "); o.number(d.page); o.text(" of "); o.number(d.pages);
    o.put("</p><ul class=\"grid\">");
    for p in d.products.iter().filter(|p| p.cents > 0) {
        o.raw("<li class=\"card\" id=\"p"); o.digits(p.id); o.raw("\" data-stock=\""); o.digits(p.stock); o.raw("\"><a href=\"/products/"); o.escaped(&p.slug);
        o.raw("\" class=\"link "); o.escaped(&d.theme); o.raw("\"><img src=\""); o.escaped(&p.image); o.raw("\" alt=\""); o.escaped(&p.name);
        o.raw("\" width=\"320\" height=\"240\" style=\"border-radius:8px;object-fit:cover;opacity:"); o.raw(if p.stock > 0 { "1" } else { "0.5" });
        o.put("\"/></a><h3 tabindex=\"-1\">"); o.text(&p.name); o.raw("</h3><span class=\"stars\" title=\""); o.digits(p.rating); o.raw(" of 5\">");
        for n in 1..=5 { o.raw(if n <= p.rating { "<span class=\"star full\" aria-hidden=\"true\">★</span>" } else { "<span class=\"star\" aria-hidden=\"true\">★</span>" }) }
        o.put("</span> <small>"); o.text("("); o.number(p.reviews); o.text(" "); o.text(&d.reviews); o.text(")"); o.raw("</small><p class=\"price\">$"); o.cents(p.cents);
        if p.was > 0 { o.raw("<s>$<!-- -->"); o.cents(p.was); o.put("</s> <em>"); o.text(&d.sale); o.raw("</em>") }
        o.put("</p>");
        if !p.tags.is_empty() { o.put("<ul class=\"tags\">"); for t in &p.tags { o.put("<li>"); o.text(t); o.put("</li>") } o.put("</ul>") }
        o.put("<p class=\"short\">"); o.text(&p.text[..p.text.len().min(60)]); o.text("…"); o.raw("</p><button type=\"button\" class=\"button button-primary\"");
        if p.stock == 0 { o.raw(" disabled=\"\"") }
        o.put(" aria-pressed=\"false\">"); o.text(if p.stock > 0 { &d.buy } else { &d.sold_out }); o.put("</button></li>");
    }
    o.put("</ul></main><footer>");
    for c in &d.columns { o.put("<section><h4>"); o.text(&c.title); o.put("</h4><ul>"); for l in &c.links { o.link(l, &d.theme, false) } o.put("</ul></section>") }
    o.put("<p>© <!-- -->2027<!-- --> Shop</p></footer></div>");
    o.bytes
}
fn measure(n: u32, d: &Data, wanted: &[u8]) {
    let ours = page(d, wanted.len());
    if let Some(i) = (0..wanted.len().max(ours.len())).find(|&i| ours.get(i) != wanted.get(i)) {
        println!("{n} products: another page at {i}:\n  {}\n  {}", String::from_utf8_lossy(&ours[i.saturating_sub(60)..(i + 60).min(ours.len())]), String::from_utf8_lossy(&wanted[i.saturating_sub(60)..(i + 60).min(wanted.len())]));
        return;
    }
    let mut times: Vec<f64> = (0..20000).map(|_| { let t = Instant::now(); black_box(page(black_box(d), wanted.len())); t.elapsed().as_secs_f64() * 1000.0 }).collect();
    times.sort_by(f64::total_cmp);
    println!("{n} products, native: {:.4} ms for {} bytes, the same as in JavaScript", times[times.len() / 2], ours.len());
}
fn main() { measure(20, &include!("data20.rs"), include_bytes!("page20.html")); measure(100, &include!("data100.rs"), include_bytes!("page100.html")) }
