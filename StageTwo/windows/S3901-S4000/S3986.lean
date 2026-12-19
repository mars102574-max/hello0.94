import Direct300.Schedule

namespace Direct300.S3986

def slice : Slice := ⟨14194818815, 14198215901, 46399548558, 46411193567, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212318 := by decide +kernel

def plan : Schedule 14194818815 14198215901 46399548558 46411193567 :=
  .leaf slice bounds.1

end Direct300.S3986
