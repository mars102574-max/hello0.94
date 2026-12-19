import Direct300.Schedule

namespace Direct300.S5381

def slice : Slice := ⟨18900698340, 18904050559, 62643266086, 62654910035, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209514 := by decide +kernel

def plan : Schedule 18900698340 18904050559 62643266086 62654910035 :=
  .leaf slice bounds.1

end Direct300.S5381
