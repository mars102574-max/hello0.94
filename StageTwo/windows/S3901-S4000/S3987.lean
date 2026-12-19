import Direct300.Schedule

namespace Direct300.S3987

def slice : Slice := ⟨14198215901, 14201612949, 46411193567, 46422838575, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212316 := by decide +kernel

def plan : Schedule 14198215901 14201612949 46411193567 46422838575 :=
  .leaf slice bounds.1

end Direct300.S3987
