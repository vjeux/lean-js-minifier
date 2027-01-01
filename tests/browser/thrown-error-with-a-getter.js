// Nobody knows when a console asks for the name, and how often.
class ShopError extends Error { get name() { return "Shop"; } }
throw new ShopError("no milk");
