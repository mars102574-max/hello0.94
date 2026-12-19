import Direct300.Schedule

namespace Direct300.S8129

def slice : Slice := ⟨28024903978, 28028196773, 94640839052, 94652483003, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205800 := by decide +kernel

def plan : Schedule 28024903978 28028196773 94640839052 94652483003 :=
  .leaf slice bounds.1

end Direct300.S8129
