import Direct300.Schedule

namespace Direct300.S3943

def slice : Slice := ⟨14048708262, 14052106981, 45898813150, 45910458161, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212420 := by decide +kernel

def plan : Schedule 14048708262 14052106981 45898813150 45910458161 :=
  .leaf slice bounds.1

end Direct300.S3943
