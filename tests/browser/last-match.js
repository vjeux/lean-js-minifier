// Engines keep the last match of a regular expression.
/a(b)/.exec("xab");
print(RegExp.$1);
