// The same for nine clicks.
var t=0,e=document.getElementById("button");function n(){e.textContent="Clicked "+t+" times"}e.addEventListener("click",function(){t+=1,10==t&&(t=11),n()}),n();
