// One name for both functions. ES2026 says that this is the same, and V8 and SpiderMonkey call the inner one twice.
function g(l){try{function e(){return"hello "+l}{function e(){return"HELLO "+l}print(e())}}catch{}return e()}print(g("you"));if(g){function a(){return 1}}else{function b(){return 2}}print(a()+typeof b)
