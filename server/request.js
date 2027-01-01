// Whole requests through TanStack Router's own handlers: matching, loading, rendering, and the script with the data.
import { createElement as h } from "react";
import { createRootRoute, createRoute, createRouter, Link, Outlet, Scripts } from "@tanstack/react-router";
import { createRequestHandler, defaultRenderHandler, defaultStreamHandler } from "@tanstack/react-router/ssr/server";
import { compiled, dataWith, inReact, median, withInsides } from "./load.js";
import { render } from "./runtime.js";

const contents = {
  "as it is": (data) => h(inReact.default, { data }),
  "insides as texts": (data) => h(withInsides.default, { data }),
  "the route's content without React": (data) => h("div", { dangerouslySetInnerHTML: { __html: render(compiled.default, { data }).html } }),
  "no content, only the router": () => null,
};
const answer = (content, data, handler) => async () => {
  const createTheRouter = () => {
    const root = createRootRoute({ component: () => h("html", null, h("head", null, h("title", null, "Shop")), h("body", null,
      h("nav", null, Array.from({ length: 20 }, (_, i) => h(Link, { key: i, to: "/c/$id", params: { id: String(i) } }, "Category " + i))), h(Outlet), h(Scripts))) });
    const route = createRoute({ getParentRoute: () => root, path: "/c/$id", loader: () => data, component: () => content(route.useLoaderData()) });
    return createRouter({ routeTree: root.addChildren([route]), isServer: true });
  };
  const response = await createRequestHandler({ request: new Request("http://localhost/c/3"), createRouter: createTheRouter })(handler);
  return (await response.text()).length;
};
console.log(`NODE_ENV=${process.env.NODE_ENV ?? ""}`);
for (const products of [20, 100]) {
  const data = dataWith(products);
  for (const [name, content] of Object.entries(contents)) console.log(`${products} products, ${name}: defaultStreamHandler ${(await median(answer(content, data, defaultStreamHandler), 3)).toFixed(2)} ms, defaultRenderHandler ${(await median(answer(content, data, defaultRenderHandler), 3)).toFixed(2)} ms`);
}
