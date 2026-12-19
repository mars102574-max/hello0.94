import Direct300.Schedule

namespace Direct300.S3037

def slice : Slice := ⟨10952288231, 10955726711, 35348434610, 35360079618, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214905 := by decide +kernel

def plan : Schedule 10952288231 10955726711 35348434610 35360079618 :=
  .leaf slice bounds.1

end Direct300.S3037
