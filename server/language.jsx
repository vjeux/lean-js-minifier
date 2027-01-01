// A page that gets a text from outside, and chooses its words by it.
const words = { en: ["Hello", "Settings"], de: ["Hallo", "Einstellungen"], fr: ["Bonjour", "Réglages"] };

export default function Page({ language }) {
  const [hello, settings] = language === "de" ? words.de : language === "fr" ? words.fr : words.en;
  return (
    <main className={language === "" ? "card unset" : "card"}>
      <h1>{hello} &amp; welcome</h1>
      <a href="/settings">{settings}</a>
    </main>
  );
}
