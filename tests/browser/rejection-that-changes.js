// A console may take the text of an error when its promise is rejected, or when it is reported.
var shopError = new Error("no milk");
Promise.reject(shopError);
shopError.message = "no tea";
