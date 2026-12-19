import Direct300.Schedule

namespace Direct300.S3703

def slice : Slice := ⟨13231886148, 13235294349, 43104010887, 43115655898, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213013 := by decide +kernel

def plan : Schedule 13231886148 13235294349 43104010887 43115655898 :=
  .leaf slice bounds.1

end Direct300.S3703
