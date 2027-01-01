// The error of the click has another name.
let e=0,b=document.getElementById("button");b.addEventListener("click",()=>{e^=1;b.textContent=e?"Saved":"Save";if(e){let r=RangeError("nothing to save");r.name="Oh";throw r}});Promise.reject(TypeError("no server"))
