import Direct300.Schedule

namespace Direct300.S0335

def slice : Slice := ⟨1345285054, 1349104167, 3892924453, 3904584721, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238695 := by decide +kernel

def plan : Schedule 1345285054 1349104167 3892924453 3904584721 :=
  .leaf slice bounds.1

end Direct300.S0335
