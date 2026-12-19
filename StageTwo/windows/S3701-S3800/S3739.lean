import Direct300.Schedule

namespace Direct300.S3739

def slice : Slice := ⟨13354555701, 13357962438, 43523231227, 43534876239, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212922 := by decide +kernel

def plan : Schedule 13354555701 13357962438 43523231227 43534876239 :=
  .leaf slice bounds.1

end Direct300.S3739
