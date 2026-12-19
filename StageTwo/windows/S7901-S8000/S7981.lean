import Direct300.Schedule

namespace Direct300.S7981

def slice : Slice := ⟨27537377117, 27540672514, 92917534543, 92929178491, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205963 := by decide +kernel

def plan : Schedule 27537377117 27540672514 92917534543 92929178491 :=
  .leaf slice bounds.1

end Direct300.S7981
