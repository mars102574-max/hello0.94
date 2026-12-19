import Direct300.Schedule

namespace Direct300.S3944

def slice : Slice := ⟨14052106981, 14055505662, 45910458161, 45922103172, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212418 := by decide +kernel

def plan : Schedule 14052106981 14055505662 45910458161 45922103172 :=
  .leaf slice bounds.1

end Direct300.S3944
