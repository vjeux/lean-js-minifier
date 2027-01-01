// The count becomes a String at the first click.
var t=0,e=document.getElementById("button");function n(){e.textContent="Clicked "+t+" times"}e.addEventListener("click",function(){t+="1",n()}),n();
