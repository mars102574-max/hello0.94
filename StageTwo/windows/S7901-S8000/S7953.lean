import Direct300.Schedule

namespace Direct300.S7953

def slice : Slice := ⟨27445098772, 27448394667, 92591503959, 92603147907, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205994 := by decide +kernel

def plan : Schedule 27445098772 27448394667 92591503959 92603147907 :=
  .leaf slice bounds.1

end Direct300.S7953
