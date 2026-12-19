import Direct300.Schedule

namespace Direct300.S3701

def slice : Slice := ⟨13225069625, 13228477907, 43080720872, 43092365879, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213018 := by decide +kernel

def plan : Schedule 13225069625 13228477907 43080720872 43092365879 :=
  .leaf slice bounds.1

end Direct300.S3701
