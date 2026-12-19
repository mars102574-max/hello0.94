import Direct300.Schedule

namespace Direct300.S7950

def slice : Slice := ⟨27435210978, 27438506927, 92556572110, 92568216060, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205997 := by decide +kernel

def plan : Schedule 27435210978 27438506927 92556572110 92568216060 :=
  .leaf slice bounds.1

end Direct300.S7950
