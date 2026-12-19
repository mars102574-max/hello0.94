import Direct300.Schedule

namespace Direct300.S4477

def slice : Slice := ⟨15858405698, 15861785088, 52117135825, 52128779771, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211212 := by decide +kernel

def plan : Schedule 15858405698 15861785088 52117135825 52128779771 :=
  .leaf slice bounds.1

end Direct300.S4477
