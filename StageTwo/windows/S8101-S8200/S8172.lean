import Direct300.Schedule

namespace Direct300.S8172

def slice : Slice := ⟨28166478453, 28169770501, 95141528880, 95153172828, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205753 := by decide +kernel

def plan : Schedule 28166478453 28169770501 95141528880 95153172828 :=
  .leaf slice bounds.1

end Direct300.S8172
