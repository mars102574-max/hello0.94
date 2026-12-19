import Direct300.Schedule

namespace Direct300.S3556

def slice : Slice := ⟨12730429340, 12733843685, 41392194502, 41403839514, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213397 := by decide +kernel

def plan : Schedule 12730429340 12733843685 41392194502 41403839514 :=
  .leaf slice bounds.1

end Direct300.S3556
