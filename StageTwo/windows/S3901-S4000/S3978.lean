import Direct300.Schedule

namespace Direct300.S3978

def slice : Slice := ⟨14167640765, 14171038154, 46306388481, 46318033492, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212337 := by decide +kernel

def plan : Schedule 14167640765 14171038154 46306388481 46318033492 :=
  .leaf slice bounds.1

end Direct300.S3978
