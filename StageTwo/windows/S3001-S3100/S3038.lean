import Direct300.Schedule

namespace Direct300.S3038

def slice : Slice := ⟨10955726711, 10959165141, 35360079618, 35371724627, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214902 := by decide +kernel

def plan : Schedule 10955726711 10959165141 35360079618 35371724627 :=
  .leaf slice bounds.1

end Direct300.S3038
