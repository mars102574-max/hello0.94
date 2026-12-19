import Direct300.Schedule

namespace Direct300.S9370

def slice : Slice := ⟨32098549994, 32101822799, 109090980266, 109102624217, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204551 := by decide +kernel

def plan : Schedule 32098549994 32101822799 109090980266 109102624217 :=
  .leaf slice bounds.1

end Direct300.S9370
