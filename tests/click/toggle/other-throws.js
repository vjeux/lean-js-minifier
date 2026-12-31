// Throws after each click.
var e=false;var n=document.getElementById("button");function t(){n.textContent=e?"On":"Off"}n.addEventListener("click",function(){e=!e;t();throw 1});t()
