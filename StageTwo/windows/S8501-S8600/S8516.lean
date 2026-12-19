import Direct300.Schedule

namespace Direct300.S8516

def slice : Slice := ⟨29297936784, 29301223008, 99147047475, 99158691423, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205389 := by decide +kernel

def plan : Schedule 29297936784 29301223008 99147047475 99158691423 :=
  .leaf slice bounds.1

end Direct300.S8516
