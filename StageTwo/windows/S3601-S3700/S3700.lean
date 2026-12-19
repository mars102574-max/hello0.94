import Direct300.Schedule

namespace Direct300.S3700

def slice : Slice := ⟨13221661301, 13225069625, 43069075859, 43080720872, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 213021 := by decide +kernel

def plan : Schedule 13221661301 13225069625 43069075859 43080720872 :=
  .leaf slice bounds.1

end Direct300.S3700
