import Direct300.Schedule

namespace Direct300.S1301

def slice : Slice := ⟨4883191921, 4886766039, 15132698241, 15144343251, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223383 := by decide +kernel

def plan : Schedule 4883191921 4886766039 15132698241 15144343251 :=
  .leaf slice bounds.1

end Direct300.S1301
