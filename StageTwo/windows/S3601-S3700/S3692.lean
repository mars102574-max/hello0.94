import Direct300.Schedule

namespace Direct300.S3692

def slice : Slice := ⟨13194393240, 13197801891, 42975915784, 42987560793, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213041 := by decide +kernel

def plan : Schedule 13194393240 13197801891 42975915784 42987560793 :=
  .leaf slice bounds.1

end Direct300.S3692
