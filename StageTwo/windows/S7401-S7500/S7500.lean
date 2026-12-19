import Direct300.Schedule

namespace Direct300.S7500

def slice : Slice := ⟨25950185659, 25953489891, 87316794879, 87328438827, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206515 := by decide +kernel

def plan : Schedule 25950185659 25953489891 87316794879 87328438827 :=
  .leaf slice bounds.1

end Direct300.S7500
