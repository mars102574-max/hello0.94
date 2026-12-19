import Direct300.Schedule

namespace Direct300.S8238

def slice : Slice := ⟨28383716594, 28387007504, 95910029540, 95921673488, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205682 := by decide +kernel

def plan : Schedule 28383716594 28387007504 95910029540 95921673488 :=
  .leaf slice bounds.1

end Direct300.S8238
