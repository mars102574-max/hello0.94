import Direct300.Schedule

namespace Direct300.S1344

def slice : Slice := ⟨5036765002, 5040333724, 15633433648, 15645078657, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223046 := by decide +kernel

def plan : Schedule 5036765002 5040333724 15633433648 15645078657 :=
  .leaf slice bounds.1

end Direct300.S1344
