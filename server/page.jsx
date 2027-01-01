// A product page as people write it: contexts, states, effects, lists, conditions, and texts beside values.
import { createContext, useCallback, useContext, useEffect, useMemo, useRef, useState } from "react";

export const Theme = createContext("light");
export const Words = createContext({});
const say = (words, key) => words[key] ?? key;

function Link({ href, active, children }) {
  const theme = useContext(Theme);
  return (
    <a href={href} className={"link " + theme + (active ? " active" : "")} aria-current={active ? "page" : undefined}>
      {children}
    </a>
  );
}

function Button({ kind = "primary", disabled, onClick, children }) {
  const [pressed, setPressed] = useState(false);
  const press = useCallback((event) => { setPressed(true); onClick?.(event); }, [onClick]);
  return (
    <button type="button" className={`button button-${kind}`} disabled={disabled} aria-pressed={pressed} onClick={press}>
      {children}
    </button>
  );
}

const Stars = ({ value }) => (
  <span className="stars" title={value + " of 5"}>
    {[1, 2, 3, 4, 5].map((n) => <span key={n} className={n <= value ? "star full" : "star"} aria-hidden="true">★</span>)}
  </span>
);

function Price({ cents, was }) {
  const words = useContext(Words);
  const text = useMemo(() => "$" + (cents / 100).toFixed(2), [cents]);
  return <p className="price">{text}{was ? <><s>${(was / 100).toFixed(2)}</s> <em>{say(words, "sale")}</em></> : null}</p>;
}

export function Card({ product }) {
  const [open, setOpen] = useState(false);
  const title = useRef(null);
  const words = useContext(Words);
  useEffect(() => { if (open) title.current.focus(); }, [open]);
  return (
    <li className="card" id={"p" + product.id} data-stock={product.stock}>
      <Link href={"/products/" + product.slug}>
        <img src={product.image} alt={product.name} width={320} height={240} style={{ borderRadius: 8, objectFit: "cover", opacity: product.stock ? 1 : 0.5 }} />
      </Link>
      <h3 ref={title} tabIndex={-1}>{product.name}</h3>
      <Stars value={product.rating} /> <small>({product.reviews} {say(words, "reviews")})</small>
      <Price cents={product.cents} was={product.was} />
      {product.tags.length > 0 && <ul className="tags">{product.tags.map((tag) => <li key={tag}>{tag}</li>)}</ul>}
      {open ? <p>{product.text}</p> : <p className="short">{product.text.slice(0, 60)}…</p>}
      <Button disabled={!product.stock} onClick={() => setOpen(!open)}>{product.stock ? say(words, "buy") : say(words, "sold out")}</Button>
    </li>
  );
}

function Nav({ items, here }) {
  return (
    <nav aria-label="Main">
      <ul>{items.map((item) => <li key={item.href}><Link href={item.href} active={item.href === here}>{item.label}</Link></li>)}</ul>
    </nav>
  );
}

function Footer({ columns }) {
  return (
    <footer>
      {columns.map((column) => (
        <section key={column.title}>
          <h4>{column.title}</h4>
          <ul>{column.links.map((link) => <li key={link.href}><Link href={link.href}>{link.label}</Link></li>)}</ul>
        </section>
      ))}
      <p>© {2027} Shop</p>
    </footer>
  );
}

function Layout({ nav, here, columns, children }) {
  return (
    <div className="layout">
      <header><h1>Shop</h1><Nav items={nav} here={here} /></header>
      <main>{children}</main>
      <Footer columns={columns} />
    </div>
  );
}

export default function Page({ data }) {
  const shown = useMemo(() => data.products.filter((product) => product.cents > 0), [data]);
  return (
    <Theme.Provider value={data.theme}>
      <Words.Provider value={data.words}>
        <Layout nav={data.nav} here={data.here} columns={data.columns}>
          <h2>{data.title}</h2>
          <p>{shown.length} products, page {data.page} of {data.pages}</p>
          <ul className="grid">{shown.map((product) => <Card key={product.id} product={product} />)}</ul>
        </Layout>
      </Words.Provider>
    </Theme.Provider>
  );
}
