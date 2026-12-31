// The same switch, written in another way: a number for the state, and arrow functions.
var n=document.getElementById("button"),e=0,t=()=>{n.textContent=e?"On":"Off"};n.addEventListener("click",()=>{e=1-e;t()});t()
