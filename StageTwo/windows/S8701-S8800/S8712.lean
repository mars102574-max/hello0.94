import Direct300.Schedule

namespace Direct300.S8712

def slice : Slice := ⟨29941723005, 29945006024, 101429261559, 101440905507, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205189 := by decide +kernel

def plan : Schedule 29941723005 29945006024 101429261559 101440905507 :=
  .leaf slice bounds.1

end Direct300.S8712
