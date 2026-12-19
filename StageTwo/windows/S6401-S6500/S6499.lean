import Direct300.Schedule

namespace Direct300.S6499

def slice : Slice := ⟨22632625598, 22635950369, 75661201522, 75672845473, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207799 := by decide +kernel

def plan : Schedule 22632625598 22635950369 75661201522 75672845473 :=
  .leaf slice bounds.1

end Direct300.S6499
