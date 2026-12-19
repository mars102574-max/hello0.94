import Direct300.Schedule

namespace Direct300.S6500

def slice : Slice := ⟨22635950369, 22639275117, 75672845473, 75684489421, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207797 := by decide +kernel

def plan : Schedule 22635950369 22639275117 75672845473 75684489421 :=
  .leaf slice bounds.1

end Direct300.S6500
