import Direct300.Schedule

namespace Direct300.S5984

def slice : Slice := ⟨20917331591, 20920668312, 69664567579, 69676211529, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208546 := by decide +kernel

def plan : Schedule 20917331591 20920668312 69664567579 69676211529 :=
  .leaf slice bounds.1

end Direct300.S5984
