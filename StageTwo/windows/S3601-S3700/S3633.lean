import Direct300.Schedule

namespace Direct300.S3633

def slice : Slice := ⟨12993209795, 12996620887, 42288860229, 42300505237, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213194 := by decide +kernel

def plan : Schedule 12993209795 12996620887 42288860229 42300505237 :=
  .leaf slice bounds.1

end Direct300.S3633
