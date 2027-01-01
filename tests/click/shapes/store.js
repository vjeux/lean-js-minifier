// A small store with subscribers, as many pages have one.
function createStore(reducer, state) {
  const subscribers = [];
  return {
    getState: () => state,
    dispatch(action) {
      state = reducer(state, action);
      subscribers.forEach(subscriber => subscriber());
    },
    subscribe(subscriber) { subscribers.push(subscriber); },
  };
}

const store = createStore((state, action) => {
  switch (action.type) {
    case "next": return { page: state.page % 3 + 1 };
    default: return state;
  }
}, { page: 1 });
const pageButton = document.getElementById("button");
const render = () => { pageButton.textContent = `Page ${store.getState().page} of 3`; };
store.subscribe(render);
pageButton.addEventListener("click", () => store.dispatch({ type: "next" }));
render();
