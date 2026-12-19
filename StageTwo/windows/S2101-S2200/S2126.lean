import Direct300.Schedule

namespace Direct300.S2126

def slice : Slice := ⟨7796023986, 7799518277, 24739831019, 24751476027, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218394 := by decide +kernel

def plan : Schedule 7796023986 7799518277 24739831019 24751476027 :=
  .leaf slice bounds.1

end Direct300.S2126
