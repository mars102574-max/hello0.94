import Direct300.Schedule

namespace Direct300.S7501

def slice : Slice := ⟨25953489891, 25956794104, 87328438827, 87340082775, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206514 := by decide +kernel

def plan : Schedule 25953489891 25956794104 87328438827 87340082775 :=
  .leaf slice bounds.1

end Direct300.S7501
