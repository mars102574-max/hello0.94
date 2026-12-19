import Direct300.Schedule

namespace Direct300.S8307

def slice : Slice := ⟨28610749267, 28614038999, 96713462047, 96725105999, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205609 := by decide +kernel

def plan : Schedule 28610749267 28614038999 96713462047 96725105999 :=
  .leaf slice bounds.1

end Direct300.S8307
