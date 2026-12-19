import Direct300.Schedule

namespace Direct300.S8480

def slice : Slice := ⟨29179621657, 29182908479, 98727865295, 98739509245, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205427 := by decide +kernel

def plan : Schedule 29179621657 29182908479 98727865295 98739509245 :=
  .leaf slice bounds.1

end Direct300.S8480
