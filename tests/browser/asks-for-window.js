var isBrowser = typeof window !== "undefined";
if (isBrowser) window.addEventListener("load", function () { print("in a browser") });
else print("no browser");
