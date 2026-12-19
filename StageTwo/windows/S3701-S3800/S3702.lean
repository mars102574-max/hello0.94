import Direct300.Schedule

namespace Direct300.S3702

def slice : Slice := ⟨13228477907, 13231886148, 43092365879, 43104010887, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213016 := by decide +kernel

def plan : Schedule 13228477907 13231886148 43092365879 43104010887 :=
  .leaf slice bounds.1

end Direct300.S3702
