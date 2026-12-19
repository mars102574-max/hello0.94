import Direct300.Schedule

namespace Direct300.S4478

def slice : Slice := ⟨15861785088, 15865164446, 52128779771, 52140423722, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211210 := by decide +kernel

def plan : Schedule 15861785088 15865164446 52128779771 52140423722 :=
  .leaf slice bounds.1

end Direct300.S4478
