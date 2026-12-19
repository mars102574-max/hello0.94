import Direct300.Schedule

namespace Direct300.S3695

def slice : Slice := ⟨13204619070, 13208027598, 43010850812, 43022495822, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213033 := by decide +kernel

def plan : Schedule 13204619070 13208027598 43010850812 43022495822 :=
  .leaf slice bounds.1

end Direct300.S3695
