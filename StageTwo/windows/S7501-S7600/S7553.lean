import Direct300.Schedule

namespace Direct300.S7553

def slice : Slice := ⟨26125283851, 26128587080, 87933924196, 87945568144, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206452 := by decide +kernel

def plan : Schedule 26125283851 26128587080 87933924196 87945568144 :=
  .leaf slice bounds.1

end Direct300.S7553
