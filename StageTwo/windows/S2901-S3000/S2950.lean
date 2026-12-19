import Direct300.Schedule

namespace Direct300.S2950

def slice : Slice := ⟨10652944191, 10656387155, 34335318787, 34346963798, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215186 := by decide +kernel

def plan : Schedule 10652944191 10656387155 34335318787 34346963798 :=
  .leaf slice bounds.1

end Direct300.S2950
