import Direct300.Schedule

namespace Direct300.S4941

def slice : Slice := ⟨17422997448, 17426362217, 57519928347, 57531572299, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210299 := by decide +kernel

def plan : Schedule 17422997448 17426362217 57519928347 57531572299 :=
  .leaf slice bounds.1

end Direct300.S4941
