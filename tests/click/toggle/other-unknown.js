// Asks for something that the page doesn't know: the run stops there, and that is the same as nothing.
var e=false;var n=document.getElementById("button");function t(){n.textContent=e?"On":"Off"}n.addEventListener("click",function(){e=!e;t();n.title});t()
