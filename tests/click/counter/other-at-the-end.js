// The same for 9007199254740991 clicks: from there on, adding 2 and then -1 leaves the count as it is, and adding 1 does not.
var t=0,e=document.getElementById("button");function n(){e.textContent="Clicked "+t+" times"}e.addEventListener("click",function(){t=t+2+-1,n()}),n();
