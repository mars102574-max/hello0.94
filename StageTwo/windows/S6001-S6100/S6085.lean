import Direct300.Schedule

namespace Direct300.S6085

def slice : Slice := ⟨21254218529, 21257552820, 70840606468, 70852250417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208394 := by decide +kernel

def plan : Schedule 21254218529 21257552820 70840606468 70852250417 :=
  .leaf slice bounds.1

end Direct300.S6085
