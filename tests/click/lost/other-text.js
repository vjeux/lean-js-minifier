// The click throws a text, which a console shows in another way.
let e=0,b=document.getElementById("button");b.addEventListener("click",()=>{e^=1;b.textContent=e?"Saved":"Save";if(e)throw "RangeError: nothing to save"});Promise.reject(TypeError("no server"))
