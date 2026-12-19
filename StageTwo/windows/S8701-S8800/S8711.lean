import Direct300.Schedule

namespace Direct300.S8711

def slice : Slice := ⟨29938439969, 29941723005, 101417617607, 101429261559, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205190 := by decide +kernel

def plan : Schedule 29938439969 29941723005 101417617607 101429261559 :=
  .leaf slice bounds.1

end Direct300.S8711
