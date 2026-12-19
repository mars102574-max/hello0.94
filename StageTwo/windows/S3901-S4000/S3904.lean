import Direct300.Schedule

namespace Direct300.S3904

def slice : Slice := ⟨13916128338, 13919528554, 45444657784, 45456302792, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212514 := by decide +kernel

def plan : Schedule 13916128338 13919528554 45444657784 45456302792 :=
  .leaf slice bounds.1

end Direct300.S3904
